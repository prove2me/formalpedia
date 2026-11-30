-- Prove2me | Theorems.hex_ce.hex_36.Thm_P2M_PositivityTheory_RgUd_T_Desc_SLF_sliceVan_of_frob__4860c53a3dc6
-- name    : P2M_PositivityTheory_RgUd_T_Desc_SLF_sliceVan_of_frob__4860c53a3dc6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:29.763459+00:00
-- url     : https://prove2.me/theorems/ce365c6d-017b-4e7f-b273-62da99af5dee
-- title:
--   P2 M Positivity Theory Rg Ud T Desc SLF slice Van of frob  4860c53a3dc6: P2 M Positivity Theory Rg Ud T Desc SLF slice Van of frob  4860c53a3dc6
-- statement:
--   The P2 M Positivity Theory Rg Ud T Desc SLF slice Van of frob  4860c53a3dc6 construction uses the P2 M Positivity Theory Rg Ud T Desc SLF slice Van of frob  4860c53a3dc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/SliceVanOfFrob.lean#L16-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/SliceVanOfFrob.lean#L16-L205

import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Definitions.hex_e8.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_SliceVanOfFrob
import Theorems.hex_27.hex_56.Thm_PositivityTheory_PfBern_Loc_restr_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker MeasureTheory
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
open PositivityTheory.PfBern.Loc (SC restr restr_surjective pullL mulInd)
open PositivityTheory.PfBern.Frob (FrobeniusReciprocity IsUnimod eqv eqvF transl translF Fib fibSmul)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000

theorem P2M_PositivityTheory_RgUd_T_Desc_SLF_sliceVan_of_frob__4860c53a3dc6 [CharZero k] (hFr : FrobeniusReciprocity) (hU : Unimod (k := k)) : SliceVan (k := k) := by sorry

alias «PositivityTheory».«RgUd».«T».«Desc».«SLF».«sliceVan_of_frob'» := P2M_PositivityTheory_RgUd_T_Desc_SLF_sliceVan_of_frob__4860c53a3dc6
