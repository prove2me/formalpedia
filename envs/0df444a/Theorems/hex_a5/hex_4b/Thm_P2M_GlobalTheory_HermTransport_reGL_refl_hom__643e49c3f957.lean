-- Prove2me | Theorems.hex_a5.hex_4b.Thm_P2M_GlobalTheory_HermTransport_reGL_refl_hom__643e49c3f957
-- name    : P2M_GlobalTheory_HermTransport_reGL_refl_hom__643e49c3f957
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:52:22.691955+00:00
-- url     : https://prove2.me/theorems/a54b820d-8531-5f99-af85-b54739b958ef
-- title:
--   P2 M Global Theory Herm Transport re GL refl hom  643e49c3f957: P2 M Global Theory Herm Transport re GL refl hom  643e49c3f957
-- statement:
--   The P2 M Global Theory Herm Transport re GL refl hom  643e49c3f957 construction uses the P2 M Global Theory Herm Transport re GL refl hom  643e49c3f957 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianClassConditionOfChartClasses.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianClassConditionOfChartClasses.lean#L19-L22

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_65.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianClassConditionOfChartClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open scoped TensorProduct

theorem P2M_GlobalTheory_HermTransport_reGL_refl_hom__643e49c3f957 {n : ℕ} (R : Type) [CommRing R] :
    (reGL (rfl : n = n) R).toMonoidHom = MonoidHom.id _ := by sorry

alias «GlobalTheory».«HermTransport».«reGL_refl_hom'» := P2M_GlobalTheory_HermTransport_reGL_refl_hom__643e49c3f957
