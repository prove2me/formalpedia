-- Prove2me | Theorems.hex_5c.hex_7b.Thm_AdvFaultPCP_claim_3_8
-- name    : AdvFaultPCP.claim_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:01.631576+00:00
-- url     : https://prove2.me/theorems/5c7bd269-bdac-5f23-8af3-57f37959b20b
-- title:
--   Claim 3.8: after i decoding rounds the residual error lies in S^{λ_Dec}_i[F](supp e)
-- statement:
--   In the setting of the proof of Lemma 3.5: $C^i\subseteq\mathbb F_q^n$ are codes, $c\in\bigotimes_iC^i$, and $z_i\in\mathbb F_q^{[n]^u}$ is the state of the code dits after $i$ rounds of decoding ($z_0=y=c+e$), round $i$ running the decoder of $C^i$ on every direction-$i$ column. The fault-free decoder of $C^i$ computes a function $\mathrm{Dec}_i$ with $\mathrm{Dec}_i(w)=c'$ whenever $c'\in C^i$ and $|w-c'|<\lambda_{Dec}$, and $\hat F\subseteq[n]^u$ meets the column of every decoder copy on which the fault acts, so that on every direction-$i$ column $L$ disjoint from $\hat F$, $z_i|_L=\mathrm{Dec}_i(z_{i-1}|_L)$. Then for $i\in\{0,\dots,u\}$, $\mathrm{supp}(z_i-c)\subseteq S^{\lambda_{Dec}}_i[\hat F](\mathrm{supp}(e))$.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: R_{≤ i·T_Dec}[F](y), the state of the dits N after i rounds of the circuit of Lemma 3.5, and F = ⋃_t supp(F_t) ⊆ N → any sequence z_0, …, z_u of words with z_i|_L = Dec_i(z_{i−1}|_L) on every direction-i column L disjoint from F̂, F̂ a set meeting every column whose decoder copy is faulty; reason: these are the two facts the proof uses (a fault-free decoder copy outputs the nearest codeword within λ_Dec; faults only affect the copies they touch); fault supports also lie on decoder ancillas, which the paper's F ⊆ N does not cover, so F̂ maps every faulty location to a point of its copy's column
--   - encoding: directions 1, …, u → Fin u, z indexed by ℕ; reason: 0-based index
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 3.8 (proof of Lemma 3.5), p. 27

import Definitions.hex_26.hex_19.Def_PrivPCP_tensorCode
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 3.8 (proof of Lemma 3.5; arXiv:2608.16860v1, p. 27), stated over the objects of the
proof. The circuit of Lemma 3.5 runs, in round `i = 1, …, u`, the radius-`λ_Dec` decoder of `C^i`
on every direction-`i` column; `z i` is the state of the code dits `[n]^u` after `i` rounds
(`R_{≤ i·T_Dec}[F](y)`, `z 0 = y = c + e`), and `F̂ ⊆ [n]^u` contains, for every decoder copy on
which the fault acts, a point of that copy's column. The two properties the proof uses are:
a fault-free decoder copy on a column `L` maps a word within distance `< λ_Dec` of a codeword
`c'` of `C^i` to `c'` (`Dec i` is the fault-free function of the decoder), and decoder copies on
columns disjoint from `F̂` are fault-free. Then for `i ∈ {0, …, u}`,
`supp(z_i - c) ⊆ S^{λ_Dec}_i[F̂](supp e)`. -/
theorem claim_3_8 {F : Type} [Field F] [Fintype F] (u n : ℕ)
    (C : Fin u → Submodule F (Fin n → F)) (lamDec : ℝ)
    (Dec : Fin u → (Fin n → F) → (Fin n → F))
    (hDec : ∀ (i : Fin u) (w : Fin n → F), ∀ c' ∈ C i, (wt (w - c') : ℝ) < lamDec → Dec i w = c')
    (c : (Fin u → Fin n) → F) (hc : c ∈ PrivPCP.tensorCode (Ω := fun _ : Fin u => Fin n) C)
    (Fhat : Finset (Fin u → Fin n)) (z : ℕ → (Fin u → Fin n) → F)
    (hz : ∀ (i : Fin u) (j : Fin u → Fin n), Disjoint Fhat (line (n := fun _ => n) i j) →
      lineRestrict (n := fun _ => n) (z (i.val + 1)) i j =
        Dec i (lineRestrict (n := fun _ => n) (z i.val) i j)) :
    ∀ i, i ≤ u →
      suppFin (z i - c) ⊆ Sset lamDec Fhat (suppFin (z 0 - c)) i := by sorry

end AdvFaultPCP
