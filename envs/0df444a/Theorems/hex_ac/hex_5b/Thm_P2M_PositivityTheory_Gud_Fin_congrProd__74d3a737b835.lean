-- Prove2me | Theorems.hex_ac.hex_5b.Thm_P2M_PositivityTheory_Gud_Fin_congrProd__74d3a737b835
-- name    : P2M_PositivityTheory_Gud_Fin_congrProd__74d3a737b835
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:51:12.263584+00:00
-- url     : https://prove2.me/theorems/ac5be758-f9c3-56b3-b074-38c48ebd7409
-- title:
--   P2 M Positivity Theory Gud Fin congr Prod  74d3a737b835: P2 M Positivity Theory Gud Fin congr Prod  74d3a737b835
-- statement:
--   The P2 M Positivity Theory Gud Fin congr Prod  74d3a737b835 construction uses the P2 M Positivity Theory Gud Fin congr Prod  74d3a737b835 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/CongrProd.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/CongrProd.lean#L20-L23

import Definitions.hex_a5.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PSSeg
import Definitions.hex_cb.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PSLang
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
import Definitions.hex_d8.hex_57.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PUnit
import Definitions.hex_39.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PCentred
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_67.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIffStatement
import Definitions.hex_88.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_CongrProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Fin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_Gud_Fin_congrProd__74d3a737b835 {h N : ℕ} {x y : Fin h → IrrGL k} (e : x = y) (hx : ∑ a, (x a).1 = N) (hy : ∑ a, (y a).1 = N) :
    Nonempty ((prodIrr x hx).Equiv (prodIrr y hy)) := by sorry

alias «PositivityTheory».«Gud».«Fin».«congrProd'» := P2M_PositivityTheory_Gud_Fin_congrProd__74d3a737b835
