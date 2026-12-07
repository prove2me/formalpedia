-- Prove2me | Theorems.hex_78.hex_26.Thm_GlobalTheory_FrameTransport_finCl_card_le
-- name    : GlobalTheory.FrameTransport.finCl_card_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:36.631019+00:00
-- url     : https://prove2.me/theorems/7826fc9f-cb97-5f3d-9b5c-9327341e27ef
-- title:
--   Frame Transport: fin Cl card le
-- statement:
--   The Frame Transport construction uses the fin Cl card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteVertexClassesCardLePrincipalCongruence.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteVertexClassesCardLePrincipalCongruence.lean#L68-L84

import Mathlib
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealTrivialPointFiniteAdelicHomEqStatement
import Definitions.hex_d3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjStandardUnitaryMemUnitaryFiniteAdelicStatement
import Definitions.hex_bc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjStandardRationalMemUnitaryRationalStatement
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugatePrincipalCongruenceMemLatticeCongrStatement
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardUnitaryFrameConjEqStatement
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteVertexClassesCardLePrincipalCongruence
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory GlobalTheory.FrameTransport

theorem GlobalTheory.FrameTransport.finCl_card_le : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) {U : Set T}, Std G U → ∀ X : Node, DefNode D.R.m X → ∀ 𝔪 : Ideal (𝓞 D.host.E), 𝔪 ≠ ⊥ → ∀ K : Subgroup (GL (Fin (G.V X).rank) (Lev.EAf D)), congLev D.sp.cm (G.V X).gram (G.Λ X) 𝔪 ≤ K → (Nat.card (FinCl (G.V X) K) : ℝ) ≤ hBd D (G.V X).rank * (Ideal.absNorm 𝔪 : ℝ) ^ ((G.V X).rank ^ 2) := by sorry
