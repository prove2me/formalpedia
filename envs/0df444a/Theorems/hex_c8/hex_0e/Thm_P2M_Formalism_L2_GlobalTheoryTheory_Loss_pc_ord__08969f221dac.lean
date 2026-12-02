-- Prove2me | Theorems.hex_c8.hex_0e.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Loss_pc_ord__08969f221dac
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Loss_pc_ord__08969f221dac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:23.726958+00:00
-- url     : https://prove2.me/theorems/c80e951e-f564-50ea-8d50-5421773fc5e3
-- title:
--   P2 M Formalism L2 Global Theory Theory Loss pc ord  08969f221dac: P2 M Formalism L2 Global Theory Theory Loss pc ord  08969f221dac
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Loss pc ord  08969f221dac construction uses the P2 M Formalism L2 Global Theory Theory Loss pc ord  08969f221dac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L838-L841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L838-L841

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)

theorem P2M_Formalism_L2_GlobalTheoryTheory_Loss_pc_ord__08969f221dac (D : D7) (e : ℕ) (he : e = D.R.e) (p : ℕ) (hpp : p.Prime) (hc0 : G.IsResidueClassZero D p) :
    ∃ hl : Nat.Coprime p (4 * 2 ^ e), orderOf (Formalism.RankGapBounds.LocalQuadraticParts.hOf e p hl) = addOrderOf (D.R.h (G.hP D p)) := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Loss».«pc_ord'» := P2M_Formalism_L2_GlobalTheoryTheory_Loss_pc_ord__08969f221dac
