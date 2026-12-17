-- Prove2me | Theorems.hex_4e.hex_32.Thm_GlobalTheory_RealMult_isRapoport_of_level
-- name    : GlobalTheory.RealMult.isRapoport_of_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:53:54.013691+00:00
-- url     : https://prove2.me/theorems/4e32ac74-b9b9-540e-b386-29060d9e4d79
-- title:
--   Real Mult: is Rapoport of level
-- statement:
--   The Real Mult construction uses the is Rapoport of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRapoportOfIsUnitDiscr.lean#L14-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRapoportOfIsUnitDiscr.lean#L14-L37

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleOfFaithfullyFlatBaseChangeTensorInt
import Definitions.hex_af.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRapoportOfIsUnitDiscr
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult

theorem GlobalTheory.RealMult.isRapoport_of_level (hDP : GlobalTheory.Published.DelignePappasModel) (F : Type) [Field F] [NumberField F]
    [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ) (hN : 3 ≤ N) (R : Type) [CommRing R] (hNR : IsUnit (N : R))
    (hd : IsUnit ((NumberField.discr F : ℤ) : R)) (X : Obj F 𝔠 (Sp R)) (α : X.Level N) : X.IsRapoport := by sorry
