-- Prove2me | Theorems.hex_77.hex_58.Thm_GlobalTheory_SeeSaw_TwLev_exists_glint_of_rat
-- name    : GlobalTheory.SeeSaw.TwLev.exists_glint_of_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:31:39.099271+00:00
-- url     : https://prove2.me/theorems/775859e6-28d4-5479-98bb-8aaa0e61a366
-- title:
--   Tw Lev: exists glint of rat
-- statement:
--   The Tw Lev construction uses the exists glint of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedTupleReadingLevelCharacter.lean#L18-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedTupleReadingLevelCharacter.lean#L18-L59

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.SeeSaw.TwLev.exists_glint_of_rat [NeZero n] (P : HeightOneSpectrum (𝓞 E)) {z : GL (Fin n) (AfE F E)} (hz : z ∈ St (1 : GL (Fin n) (AfE F E)))
    (hr : ∀ i j, ∃ e : E, adAt F P ((z : Matrix (Fin n) (Fin n) (AfE F E)) i j) = algebraMap E _ e) :
    ∃ c : GLint E n P, (∀ i j, adAt F P ((z : Matrix (Fin n) (Fin n) (AfE F E)) i j) = algebraMap E _ (c.1 (Pi.single j 1) i)) ∧
      GlobalTheory.TopStep.redGL n P c = redAt 1 P ⟨z, hz⟩ := by sorry
