-- Prove2me | Theorems.hex_95.hex_dc.Thm_ZeroCapacityChannels_private_horodecki_superactivation
-- name    : ZeroCapacityChannels.private_horodecki_superactivation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:35.764407+00:00
-- url     : https://prove2.me/theorems/95dc26d9-5f2f-5731-9ec3-026c63d5304a
-- title:
--   Superactivation of every private Horodecki channel — $Q_A(N_H)>0$, and a finite erasure channel gives $Q(N_H\otimes A_e)>0$ while $Q(N_H)=Q(A_e)=0$
-- statement:
--   Let $N_H$ be any private Horodecki channel: finite-dimensional, with PPT Choi matrix and $P(N_H)>0$. Then:
--   1. $Q_A(N_H)>0$, where $Q_A$ is the symmetric-side-channel assisted capacity;
--   2. $Q(N_H)=0$;
--   3. there is a 50% erasure channel $A_e$ with a finite input $\mathbb C^m$ that is a symmetric channel with $Q(A_e)=0$ and $Q(N_H\otimes A_e)>0$.
--
--   So any private Horodecki channel can be combined with a finite symmetric channel to give positive quantum capacity.
--
--   Differences from the source:
--   - generalization: 'any private Horodecki channel can be combined with a finite symmetric channel to give positive quantum capacity' → the finite symmetric channel is a 50% erasure channel halfErasure (Fin m), with IsSymmetricChannel proved as a clause; reason: a specific witness that is itself shown symmetric implies the page's existence claim; it is the SOM's construction ('a 50%-erasure channel Ae with finite-dimensional input and output systems plays the role of A')
--   - reading: 'the two zero-capacity channels N_H and A' → explicit clauses Q N_H = 0 and Q A_e = 0; reason: the page calls them zero-capacity channels; Q(N_H) = 0 is the cited fact for Horodecki channels (refs 14, 15), stated as a conclusion, not assumed
--   - reading: Q_A(N) = Q(N × A) with A 'a symmetric channel of unbounded dimension (the strongest such channel)' → QA N := ⨆ over finite-dimensional symmetric channels S : Fin m → Fin n of Q(N ⊗ S), valued in EReal; reason: an unbounded-dimensional channel is not a finite-dimensional object; as the strongest symmetric channel A dominates every finite one and is their limit, so Q(N × A) is this supremum (Smith–Smolin–Winter); EReal makes the supremum the true least upper bound
--   - reading: Q(N), 'the best known expression … the regularization of Q(1)': Q(N) = lim_n (1/n) Q(1)(N^{×n}) → Q N := sup_{n≥1} Q1(N^{⊗n})/n, with Q1 the supremum of Ic over input density matrices; reason: the paper uses the regularized formula (refs 8-10) and never the operational definition; the sequence is superadditive, so the limit equals the supremum (Fekete)
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Superactivation of every private Horodecki channel (p. 6)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki

/-!
Smith, Yard, arXiv:0807.4935v2, p. 6 (PDF 6): "It follows that any private Horodecki channel
`N_H` has a positive assisted capacity, and thus the two zero-capacity channels `N_H` and `A`
satisfy `Q_A(N_H) = Q(N_H × A) > 0`. Although our construction involves systems of unbounded
dimension, one can show that any private Horodecki channel can be combined with a finite
symmetric channel to give positive quantum capacity." The finite symmetric channel is the 50%
erasure channel of SOM pp. 1–2 ("a 50%-erasure channel `A_e` with finite-dimensional input and
output systems plays the role of `A`").
-/

namespace ZeroCapacityChannels

/-- **Superactivation of every private Horodecki channel (p. 6).** Every private Horodecki channel
`N_H` (PPT Choi matrix, `P(N_H) > 0`) has zero quantum capacity and positive assisted capacity
`Q_A(N_H) > 0`, and some finite 50% erasure channel `A_e` (input `Fin m`), which is a symmetric
channel of zero quantum capacity, has `Q(N_H ⊗ A_e) > 0`. -/
theorem private_horodecki_superactivation {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : WildeQIT.QChannel a b) (hN : IsPrivateHorodecki N) :
    (0 : EReal) < QA N ∧ Q N = 0 ∧
      ∃ m : ℕ, IsSymmetricChannel (halfErasure (Fin m)) ∧ Q (halfErasure (Fin m)) = 0 ∧
        0 < Q (tensorChannel N (halfErasure (Fin m))) := by sorry

end ZeroCapacityChannels
