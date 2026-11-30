-- Prove2me | Theorems.hex_a8.hex_79.Thm_PositivityTheory_RgGu_NR_derEquiv
-- name    : PositivityTheory.RgGu.NR.derEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:32:40.251679+00:00
-- url     : https://prove2.me/theorems/a879a90a-0551-5ac0-b60a-ffd9d2f02f0c
-- title:
--   NR: der Equiv
-- statement:
--   The NR construction uses the der Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComapTwKer.lean#L402-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ComapTwKer.lean#L402-L429

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open DerEq
set_option maxHeartbeats 2000000

theorem PositivityTheory.RgGu.NR.derEquiv (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    DerEquiv k := by sorry
