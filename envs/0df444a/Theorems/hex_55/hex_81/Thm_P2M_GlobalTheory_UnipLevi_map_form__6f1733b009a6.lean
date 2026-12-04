-- Prove2me | Theorems.hex_55.hex_81.Thm_P2M_GlobalTheory_UnipLevi_map_form__6f1733b009a6
-- name    : P2M_GlobalTheory_UnipLevi_map_form__6f1733b009a6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:26:07.245103+00:00
-- url     : https://prove2.me/theorems/558154e2-7e5f-5cea-ae5b-05577c8220b0
-- title:
--   P2 M Global Theory Unip Levi map form  6f1733b009a6: P2 M Global Theory Unip Levi map form  6f1733b009a6
-- statement:
--   The P2 M Global Theory Unip Levi map form  6f1733b009a6 construction uses the P2 M Global Theory Unip Levi map form  6f1733b009a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L354-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L354-L357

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

theorem P2M_GlobalTheory_UnipLevi_map_form__6f1733b009a6 {D : D7} {a b : ℕ} (P : Matrix (Fin a) (Fin b) D.host.E) (G : Matrix (Fin a) (Fin a) D.host.E) :
    HMul.hMul (cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig) (P.map (incA D))) (G.map (incA D)) =
      (cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * G).map (incA D) := by sorry

alias «GlobalTheory».«UnipLevi».«map_form'» := P2M_GlobalTheory_UnipLevi_map_form__6f1733b009a6
