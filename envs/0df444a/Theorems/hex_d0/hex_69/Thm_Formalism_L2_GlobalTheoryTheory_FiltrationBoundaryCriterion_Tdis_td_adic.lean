-- Prove2me | Theorems.hex_d0.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_Tdis_td_adic
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.Tdis.td_adic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:03.060123+00:00
-- url     : https://prove2.me/theorems/d0695e75-3f9d-583f-9464-c3a7bac2a45b
-- title:
--   Tdis: td adic
-- statement:
--   The Tdis construction uses the td adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL1/AdelicLatticeLinkFamily.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL1/AdelicLatticeLinkFamily.lean#L19-L33

import Mathlib
import Definitions.hex_37.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_Statement
import Definitions.hex_75.hex_33.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_SingleMemLam
import Definitions.hex_8a.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_SingleMemOrb
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_32.hex_d7.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_AdelicLatticeLinkFamily
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain TensorProduct NumberField Topology
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.Tdis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.Tdis.td_adic (v : HeightOneSpectrum (𝓞 F)) : TotallyDisconnectedSpace (v.adicCompletion F) := by sorry
