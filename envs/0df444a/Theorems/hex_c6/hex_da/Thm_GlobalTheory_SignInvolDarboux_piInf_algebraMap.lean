-- Prove2me | Theorems.hex_c6.hex_da.Thm_GlobalTheory_SignInvolDarboux_piInf_algebraMap
-- name    : GlobalTheory.SignInvolDarboux.piInf_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:53:55.144491+00:00
-- url     : https://prove2.me/theorems/c6da82dd-fb45-5181-845b-340a1f425b17
-- title:
--   Sign Invol Darboux: pi Inf algebra Map
-- statement:
--   The Sign Invol Darboux construction uses the pi Inf algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDarbouxComplexStructureTwoInvolutions.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDarbouxComplexStructureTwoInvolutions.lean#L130-L136

import Mathlib
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_a3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfComStatement
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlaceStatement
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDarbouxComplexStructureTwoInvolutions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_RealScalar_piInf_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacLn
open GlobalTheory GlobalTheory.SignInvolDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {α β : Type}

theorem GlobalTheory.SignInvolDarboux.piInf_algebraMap {w : InfinitePlace F} (τ : EmbOver E w) (a : AF F) :
    piInf τ (algebraMap (AF F) (AE F E) a) = InfinitePlace.Completion.extensionEmbedding w (a.1 w) := by sorry
