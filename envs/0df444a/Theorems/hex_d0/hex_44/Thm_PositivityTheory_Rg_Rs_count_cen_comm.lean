-- Prove2me | Theorems.hex_d0.hex_44.Thm_PositivityTheory_Rg_Rs_count_cen_comm
-- name    : PositivityTheory.Rg.Rs.count.cen_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:54.704858+00:00
-- url     : https://prove2.me/theorems/d044321d-2178-5a55-9038-c1a760d90bad
-- title:
--   count: cen comm
-- statement:
--   The count construction uses the cen comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L39-L40

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.count
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.count.cen_comm (g : AdelicGLn.AdelicGL K n) : cen K n * g = g * cen K n := by sorry
