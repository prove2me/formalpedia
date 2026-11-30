-- Prove2me | Theorems.hex_51.hex_fe.Thm_LindbladTolerant_Testing_PROT_flag_preparation
-- name    : LindbladTolerant.Testing.PROT.flag_preparation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:59.078721+00:00
-- url     : https://prove2.me/theorems/51fef389-3f83-530c-ae0f-4a1ae298f12e
-- title:
--   Flag-and-store preparation of the jump state: leaf states of Algorithm 1
-- statement:
--   This lemma describes the preparation stage of Algorithm 1 (p.26), using the finite-time block of Eq. (94).
--
--   Let $S,R$ be $n$-qubit registers and let $|\Phi\rangle$ be the maximally entangled state on $SR$. Write $\Pi=I-|\Phi\rangle\langle\Phi|$. Fix a number of storage slots $C$, each holding a copy of $SR$. There exist an initial density matrix $\rho_0$ on $S\otimes R\otimes(SR)^{\otimes C}$ and, for every Boolean history $h$, completely positive maps $F_{h,0},F_{h,1}$ with $F_{h,0}+F_{h,1}$ trace preserving. Neither the state nor the maps depend on the unknown generator. They have the following property.
--
--   Let $\mathcal E=e^{t\mathcal L}$ be completely positive and trace preserving. Set $B=\Pi\,\mathrm{Choi}(\mathcal E)\,\Pi$, $p=\operatorname{Tr}B$, and $\sigma=B/p$ (with $\sigma=0$ if $p=0$). Define $\rho_f$ by the recursion of the binary-flag protocol: alternately apply $\mathcal E\otimes\mathrm{Id}$ to $S$, then $F_{f_{<j},f_j}$. Write $K(f)$ for the number of ones in $f\in\{0,1\}^M$. Then:
--
--   1. $\sigma$ is Hermitian;
--   2. $\operatorname{Tr}\rho_f=\prod_j p^{f_j}(1-p)^{1-f_j}$ for every $f$;
--   3. if $K(f)\ge C$, then for every operator $E$ on the slots
--   $$\operatorname{Tr}\big[(I_{SR}\otimes E)\rho_f\big]=\Big(\prod_j p^{f_j}(1-p)^{1-f_j}\Big)\operatorname{Tr}\big[E\,\sigma^{\otimes C}\big].$$
--
--   The maps implement the two-outcome measurement $\{|\Phi\rangle\langle\Phi|,\Pi\}$ on $SR$ after each oracle call. On success, the post-measurement $SR$ state is swapped into the first empty slot (or discarded if all slots are full). After every attempt $SR$ is re-prepared in $|\Phi\rangle$. Item 3 says that, conditioned on any flag string with at least $C$ successes, the stored slots hold $C$ independent copies of the finite-time conditional state $\sigma$.
--
--   **Formalization Note** $B$ and $\sigma$ are `preparedBlock g t` and `preparedConditional g t`. $\sigma^{\otimes C}$ is written entrywise as $\prod_c\sigma_{i_c j_c}$. The lift $I\otimes E$ is written entrywise.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, Algorithm 1 (p.26) steps 2-3, Eq. (94) and the proof of Theorem 5.1 (p.27)

import Definitions.hex_69.hex_6f.Def_LindbladTolerant_Testing_algorithm

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators

namespace LindbladTolerant.Testing.PROT

theorem flag_preparation {n : ℕ} (C : ℕ) :
    ∃ (init : Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
      (F : List Bool → Bool → Super (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))
        (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))),
      IsDensity init ∧ (∀ h b, IsCP (F h b)) ∧
      (∀ (h : List Bool) (x : Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n)))),
        (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace) ∧
      ∀ (g : Super (Qubits n) (Qubits n)) (t : ℝ), IsCP (evolution g t) →
        (∀ x : Op (Qubits n), (applySuper (evolution g t) x).trace = x.trace) →
        (preparedConditional g t).IsHermitian ∧
        ∀ (M : ℕ) (f : Fin M → Bool),
          (((List.ofFn f).foldl
              (fun (st : List Bool × Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
                  (c : Bool) =>
                (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
              ([], init)).2).trace.re = flagsWeight (preparedBlock g t).trace.re f ∧
          (C ≤ successCount f → ∀ E : Op (Fin C → Qubits n × Qubits n),
            ((Matrix.of (fun (i j : Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))) =>
                if i.1 = j.1 ∧ i.2.1 = j.2.1 then E i.2.2 j.2.2 else 0)) *
              ((List.ofFn f).foldl
                (fun (st : List Bool × Op (Qubits n × (Qubits n × (Fin C → Qubits n × Qubits n))))
                    (c : Bool) =>
                  (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
                ([], init)).2).trace.re =
              flagsWeight (preparedBlock g t).trace.re f *
                (E * Matrix.of (fun (i j : Fin C → Qubits n × Qubits n) =>
                  ∏ c, preparedConditional g t (i c) (j c))).trace.re) := by sorry

end LindbladTolerant.Testing.PROT
