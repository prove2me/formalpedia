-- Prove2me | Theorems.hex_72.hex_62.Thm_GlobalTheory_RealMult_LocalGen_nonempty_detGen_of_basis
-- name    : GlobalTheory.RealMult.LocalGen.nonempty_detGen_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:30.205422+00:00
-- url     : https://prove2.me/theorems/7262e787-2068-5059-ab67-5e0b5176ef4d
-- title:
--   Local Gen: nonempty det Gen of basis
-- statement:
--   The Local Gen construction uses the nonempty det Gen of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantGeneratorLocallyExists.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantGeneratorLocallyExists.lean#L35-L39

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_aa.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExists
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.LocalGen
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}

theorem GlobalTheory.RealMult.LocalGen.nonempty_detGen_of_basis {R : Type} [CommRing R] (X : Obj F 𝔠 (Sp R))
    (b : Module.Basis (Fin (Module.finrank ℚ F)) R X.Lie) : Nonempty X.DetGen := by sorry
