-- Prove2me | Theorems.hex_53.hex_83.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_iff
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_read_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:03.875389+00:00
-- url     : https://prove2.me/theorems/53833069-c251-5db7-8ccb-7fc1d90d536a
-- title:
--   Rec: gh read iff
-- statement:
--   The Rec construction uses the gh read iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L138-L147

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
variable [Fintype m] [Fintype n]

theorem Formalism.L2.PairingIndexBounds.Rec.gh_read_iff (hC : ClosChar) (I : Ideal R) {γ t B : R} (v : HeightOneSpectrum R) (hγ0 : γ ≠ 0)
    (hγI : γ ∈ I) (ht : t ∉ v.asIdeal) (hto : ∀ c ∈ I, ∃ o : R, t * c = γ * o)
    (hcopB : ∀ s : R, s ∉ v.asIdeal → IsCoprime s B) (Y : Submodule R (Matrix m n K)) {d : R} (hd : d ≠ 0)
    (hl : LowB d (Y : Set (Matrix m n K))) {w : Matrix m n K} (hB : B • w ∈ I • Y) :
    w ∈ I • Y ↔ matI v ((algebraMap R K γ)⁻¹ • w) ∈ hatY v Y := by sorry
