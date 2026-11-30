-- Prove2me | Theorems.hex_59.hex_0f.Thm_P2M_Formalism_L2_Col_lW_eq_lw__9b2bb69c8878
-- name    : P2M_Formalism_L2_Col_lW_eq_lw__9b2bb69c8878
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:59.084201+00:00
-- url     : https://prove2.me/theorems/590f5b4b-6a89-563f-b0c5-02960795c273
-- title:
--   P2 M Formalism L2 Col l W eq lw  9b2bb69c8878: P2 M Formalism L2 Col l W eq lw  9b2bb69c8878
-- statement:
--   The P2 M Formalism L2 Col l W eq lw  9b2bb69c8878 construction uses the P2 M Formalism L2 Col l W eq lw  9b2bb69c8878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LocWLemmas.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LocWLemmas.lean#L39-L39

import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_61.Def_Formalism_SizeWindowBrackets_JointCSlopeExists
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]

theorem P2M_Formalism_L2_Col_lW_eq_lw__9b2bb69c8878 (w : HeightOneSpectrum (𝓞 K)) : lW w = Formalism.BasicNotions.lw K w := by sorry

alias «Formalism».«L2».«Col».«lW_eq_lw₂» := P2M_Formalism_L2_Col_lW_eq_lw__9b2bb69c8878
