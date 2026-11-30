-- Prove2me | Theorems.hex_48.hex_d0.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_fwd
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_read_fwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:45:56.719923+00:00
-- url     : https://prove2.me/theorems/48d0eb2a-7a70-495e-9c5b-eed94d590233
-- title:
--   Rec: gh read fwd
-- statement:
--   The Rec construction uses the gh read fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L102-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L102-L124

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

theorem Formalism.L2.PairingIndexBounds.Rec.gh_read_fwd (I : Ideal R) {γ t : R} (v : HeightOneSpectrum R) (hγ0 : γ ≠ 0) (ht : t ∉ v.asIdeal)
    (hto : ∀ c ∈ I, ∃ o : R, t * c = γ * o) (Y : Submodule R (Matrix m n K)) {w : Matrix m n K}
    (hw : w ∈ I • Y) : ∃ s : R, s ∉ v.asIdeal ∧ s • ((algebraMap R K γ)⁻¹ • w) ∈ Y := by sorry
