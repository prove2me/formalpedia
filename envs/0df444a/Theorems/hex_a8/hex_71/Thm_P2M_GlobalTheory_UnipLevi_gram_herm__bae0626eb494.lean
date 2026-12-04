-- Prove2me | Theorems.hex_a8.hex_71.Thm_P2M_GlobalTheory_UnipLevi_gram_herm__bae0626eb494
-- name    : P2M_GlobalTheory_UnipLevi_gram_herm__bae0626eb494
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:54.976114+00:00
-- url     : https://prove2.me/theorems/a8714dad-0683-51e9-bb44-4223041457c1
-- title:
--   P2 M Global Theory Unip Levi gram herm  bae0626eb494: P2 M Global Theory Unip Levi gram herm  bae0626eb494
-- statement:
--   The P2 M Global Theory Unip Levi gram herm  bae0626eb494 construction uses the P2 M Global Theory Unip Levi gram herm  bae0626eb494 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L381-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L381-L382

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_UnipLevi_gram_herm__bae0626eb494 {D : D7} (V : HSp D) : cT (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram = V.gram := by sorry

alias «GlobalTheory».«UnipLevi».«gram_herm'» := P2M_GlobalTheory_UnipLevi_gram_herm__bae0626eb494
