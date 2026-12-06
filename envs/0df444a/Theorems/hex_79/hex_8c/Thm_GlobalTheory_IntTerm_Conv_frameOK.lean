-- Prove2me | Theorems.hex_79.hex_8c.Thm_GlobalTheory_IntTerm_Conv_frameOK
-- name    : GlobalTheory.IntTerm.Conv.frameOK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:58.263227+00:00
-- url     : https://prove2.me/theorems/798cefde-9ade-5099-9f81-49fe6b5c28da
-- title:
--   Conv: frame OK
-- statement:
--   The Conv construction uses the frame OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L188-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L188-L196

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Definitions.hex_6e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubMemDifferentIdeal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions IsDedekindDomain
open Formalism.MainNotions.S (FlagG XS ddS FrameOK)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS XLam IsFixedConv FixedHyp)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm GlobalTheory.IntTerm.Conv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem GlobalTheory.IntTerm.Conv.frameOK {T : D.host.E} {Λ : Submodule (𝓞 D.host.E) (Fin (hS D).rank → D.host.E)}
    {F : LFlag (hS D) D.R.rS T}
    (h : IntFrame (starRingEnd D.host.E) (hS D).gram T Λ (coMat (hS D) (Formalism.MainNotions.S.Lat.frame F))) :
    FrameOK D (latV (hS D) Λ) F := by sorry
