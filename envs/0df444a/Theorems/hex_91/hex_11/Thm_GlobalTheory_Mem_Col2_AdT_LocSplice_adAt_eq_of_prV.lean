-- Prove2me | Theorems.hex_91.hex_11.Thm_GlobalTheory_Mem_Col2_AdT_LocSplice_adAt_eq_of_prV
-- name    : GlobalTheory.Mem.Col2.AdT.LocSplice.adAt_eq_of_prV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:06.647876+00:00
-- url     : https://prove2.me/theorems/9111e681-269d-5541-9343-a35878c0f8e9
-- title:
--   Loc Splice: ad At eq of pr V
-- statement:
--   The Loc Splice construction uses the ad At eq of pr V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalGroupElementEqLevelComponentBadPrime.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalGroupElementEqLevelComponentBadPrime.lean#L12-L22

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.LocSplice

theorem GlobalTheory.Mem.Col2.AdT.LocSplice.adAt_eq_of_prV {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : HeightOneSpectrum (𝓞 E)) {z z' : AfE F E}
    (h : Formalism.UG.prV (E := E) (P.under (𝓞 F)) z = Formalism.UG.prV (E := E) (P.under (𝓞 F)) z') :
    adAt F P z = adAt F P z' := by sorry
