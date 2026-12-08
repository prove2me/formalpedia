-- Prove2me | Theorems.hex_c9.hex_d6.Thm_YardMAC_Degradable_section_9_3_commuting
-- name    : YardMAC.Degradable.section_9_3_commuting
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:28:04.888649+00:00
-- url     : https://prove2.me/theorems/c9d69325-4931-5afb-8d39-68f3f873615b
-- title:
--   Section 9.3 — diagonal operator-sum matrices; generalized dephasing $\Leftrightarrow$ commuting operator-sum representation
-- statement:
--   (a) Let $\{|x\rangle_{A'}\}$ and $\{|x\rangle_B\}$ be orthonormal bases of two $d$-level systems (indexed by one finite set $X$), $\varphi_x\in\mathbb C^E$ unit vectors, and $U=\sum_x|x\rangle_B|\varphi_x\rangle_E\langle x|_{A'}$ the isometric extension of the generalized dephasing channel $\mathcal N=\operatorname{Tr}_EU(\cdot)U^\dagger$. Its operator-sum matrices $N_e=(\langle e|\otimes1)U$ represent the channel, $\mathcal N(\rho)=\sum_eN_e\rho N_e^\dagger$, and are diagonal in the dephasing basis:
--   $$N_e=\sum_x\langle e|\varphi_x\rangle\,|x\rangle_B\langle x|_{A'}.$$
--   (b) A channel $\mathcal N$ on a $d$-level system ($A'=B=\mathbb C^d$) is a generalized dephasing channel, i.e. some orthonormal basis satisfies $\mathcal N(|x\rangle\langle x|)=|x\rangle\langle x|$ for all $x$, if and only if it has an operator-sum representation $\mathcal N(\rho)=\sum_eN_e\rho N_e^\dagger$, $\sum_eN_e^\dagger N_e=1$, whose matrices commute pairwise, $N_eN_f=N_fN_e$. Both directions are stated.
--
--   Differences from the source:
--   - encoding: "N is a generalized dephasing channel iff it has an operator sum representation consisting of matrices which commute" with bases {|x⟩_A′}, {|x⟩_B} → in (b) input and output are one system ℂ^X with one basis for both (IsGenDephasing N: ∃ unitary V, N(|x⟩⟨x|) = |x⟩⟨x|); reason: matrices A′ → B can commute only once A′ and B are identified; |A′| = |B| = d
--   - encoding: orthonormal bases {|x⟩} → columns of unitary matrices Va, Vb ∈ U(X); N_e = Vb · diag(⟨e|φ_x⟩) · Va†; reason: an orthonormal basis of ℂ^d is the column family of a unitary; Σ_x c_x |x⟩_B⟨x|_A′ = Vb diag(c) Va†
--   - encoding: an operator sum representation {N_e} → a Kraus family K : Fin m → Matrix X X ℂ for some m (IsKrausFamily K, N = krausApply K); reason: operator-sum representations are finite in finite dimension; any finite index set is relabelled by Fin m
-- source:
--   arXiv:quant-ph/0506050v1, Section 9.3 (commuting operator-sum characterization), p. 128

import Mathlib
import Definitions.hex_db.hex_26.Def_YardMAC_Degradable_Dephasing

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms
open scoped Matrix

/-- §9.3 (commuting operator-sum characterization), p. 128 (PDF 137).

(a) For the isometric extension `U = ∑ₓ |x⟩_B|φₓ⟩_E⟨x|_{A′}` of a generalized dephasing channel
(dephasing basis `|x⟩_{A′} = Va eₓ`, corresponding basis `|x⟩_B = Vb eₓ`, `Va`, `Vb` unitary,
unit vectors `φₓ ∈ ℂ^E`), the operator-sum matrices `N_e = (⟨e|_E ⊗ 1)U` represent the channel,
`N(ρ) = ∑_e N_e ρ N_e†`, and are diagonal in the dephasing basis:
`N_e = ∑ₓ ⟨e|φₓ⟩ |x⟩_B⟨x|_{A′} = Vb · diag(⟨e|φₓ⟩)ₓ · Va†`.

(b) A channel `N` on `d × d` matrices (`A′ = B = ℂ^X`) is a generalized dephasing channel
(some orthonormal basis `{|x⟩}` has `N(|x⟩⟨x|) = |x⟩⟨x|` for all `x`) if and only if it has an
operator-sum representation `{N_e}` (`∑_e N_e† N_e = 1`, `N(ρ) = ∑_e N_e ρ N_e†`) whose matrices
pairwise commute. -/
theorem section_9_3_commuting :
    (∀ {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
      (Va Vb : Matrix X X ℂ), Va ∈ Matrix.unitaryGroup X ℂ → Vb ∈ Matrix.unitaryGroup X ℂ →
      ∀ φ : X → E → ℂ, (∀ x, IsUnitVector (φ x)) →
        (∀ ρ : Matrix X X ℂ,
          isoChannel (dephasingIso Va Vb φ) ρ = krausApply (krausOf (dephasingIso Va Vb φ)) ρ) ∧
        ∀ e : E, krausOf (dephasingIso Va Vb φ) e =
          Vb * Matrix.diagonal (fun x => φ x e) * Vaᴴ) ∧
    (∀ {X : Type*} [Fintype X] [DecidableEq X] (N : Superop X X), IsChannel N →
      (IsGenDephasing N ↔
        ∃ (m : ℕ) (K : Fin m → Matrix X X ℂ), IsKrausFamily K ∧ (∀ ρ, N ρ = krausApply K ρ) ∧
          ∀ e f, K e * K f = K f * K e)) := by sorry

end YardMAC.Degradable
