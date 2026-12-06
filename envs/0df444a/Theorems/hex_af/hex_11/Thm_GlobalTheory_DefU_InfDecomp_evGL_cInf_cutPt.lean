-- Prove2me | Theorems.hex_af.hex_11.Thm_GlobalTheory_DefU_InfDecomp_evGL_cInf_cutPt
-- name    : GlobalTheory.DefU.InfDecomp.evGL_cInf_cutPt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:04:42.885814+00:00
-- url     : https://prove2.me/theorems/af117c1c-6a41-5982-93d0-5d9c665bd1f8
-- title:
--   Inf Decomp: ev GL c Inf cut Pt
-- statement:
--   The Inf Decomp construction uses the ev GL c Inf cut Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteUnitaryInfinitePointEqListProdPlaceParts.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteUnitaryInfinitePointEqListProdPlaceParts.lean#L34-L40

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryInfinitePointEqListProdPlaceParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.InfDecomp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Classical

theorem GlobalTheory.DefU.InfDecomp.evGL_cInf_cutPt (x : UA E n) (v w : InfinitePlace E) :
    evGL w (cInf (cutPt v x)) = (Pi.mulSingle w (evGL w (cInf x)) : InfinitePlace E → GL (Fin n) ℂ) v := by sorry
