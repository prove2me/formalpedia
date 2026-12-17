-- Prove2me | Theorems.hex_5d.hex_12.Thm_GlobalTheory_RealMult_LocalGen_exists_detGen_away
-- name    : GlobalTheory.RealMult.LocalGen.exists_detGen_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:53:06.630086+00:00
-- url     : https://prove2.me/theorems/5d121c89-0fb6-5d10-a6a8-6cf9072238f3
-- title:
--   Local Gen: exists det Gen away
-- statement:
--   The Local Gen construction uses the exists det Gen away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantGeneratorLocallyExists.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantGeneratorLocallyExists.lean#L41-L50

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_aa.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExists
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
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.LocalGen
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}

theorem GlobalTheory.RealMult.LocalGen.exists_detGen_away {A : Type} [CommRing A] (Y : Obj F 𝔠 (Sp A)) (p : PrimeSpectrum A) :
    ∃ g : A, g ∉ p.asIdeal ∧ ∀ (B : Type) [CommRing B] (σ : A →+* B), IsUnit (σ g) →
      ∀ (X : Obj F 𝔠 (Sp B)) (φ : X.A.left ⟶ Y.A.left), X.IsPullBy Y (spMap σ) φ → Nonempty X.DetGen := by sorry
