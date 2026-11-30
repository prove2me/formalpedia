-- Prove2me | Theorems.hex_8e.hex_84.Thm_Formalism_L2_JoinChr_locU_val
-- name    : Formalism.L2.JoinChr.locU_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:20:22.695862+00:00
-- url     : https://prove2.me/theorems/8e84c6ed-52ec-5aa1-9887-7c0089655126
-- title:
--   Join Chr: loc U val
-- statement:
--   The Join Chr construction uses the loc U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/JointCharacters/LocEMulLocE.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/JointCharacters/LocEMulLocE.lean#L43-L43

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.JoinChr
open Formalism.L2.Theta
variable (D : D7)
variable {D}

theorem Formalism.L2.JoinChr.locU_val {e : AE D} (he : e * e = e) (k : D.host.Eˣ) : ((locU he k : (AE D)ˣ) : AE D) = locE D e k := by sorry
