-- Prove2me | Theorems.hex_b8.hex_35.Thm_GlobalTheory_PartialFourierSum_summable_gen
-- name    : GlobalTheory.PartialFourierSum.summable_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:32:13.583484+00:00
-- url     : https://prove2.me/theorems/b835afd5-4656-5423-8885-044f3f1e1926
-- title:
--   Partial Fourier Sum: summable gen
-- statement:
--   The Partial Fourier Sum construction uses the summable gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummablePartialFourierAdelicSchwartzRationalPair.lean#L128-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummablePartialFourierAdelicSchwartzRationalPair.lean#L128-L169

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictTranslatedDiagonalMem
import Definitions.hex_13.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSecondVariableRapidDecayStatement
import Definitions.hex_85.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummablePartialFourierAdelicSchwartzRationalPair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct FourierTransform
open MeasureTheory GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.PartialFourierSum
open GroundTheory.Global NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.PartialFourierSum.summable_gen (f : SchwartzMap (κ ⊕ κ → mixedSpace F) ℂ) (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (b : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) :
    Summable fun uv : (κ → F) × (κ → F) => ‖adelicFourierPi F (fun t : κ → AF F =>
      schwartzBruhatTensorPi f (finiteTensor fun i => cosetIndicator J (b i))
        (Sum.elim (t + fun i => algebraMap F (AF F) (uv.1 i)) t)) (fun i => algebraMap F (AF F) (uv.2 i))‖ := by sorry
