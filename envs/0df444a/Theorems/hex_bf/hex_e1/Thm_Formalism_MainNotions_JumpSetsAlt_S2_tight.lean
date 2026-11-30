-- Prove2me | Theorems.hex_bf.hex_e1.Thm_Formalism_MainNotions_JumpSetsAlt_S2_tight
-- name    : Formalism.MainNotions.JumpSetsAlt.S2.tight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:02:47.737509+00:00
-- url     : https://prove2.me/theorems/bfe19867-9e4b-56ae-a415-f6950f64ea68
-- title:
--   S2: tight
-- statement:
--   The S2 construction uses the tight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L696-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L696-L711

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}

theorem Formalism.MainNotions.JumpSetsAlt.S2.tight {L : SizeData₂ D} {A0 : ℝ} {h : ℕ} {eta S h0 lStar : ℝ}
    {lam : D.what₂.Tau → DomWeight D.R.nV} {sh : D.what₂.Tau → ShapeData}
    (H : S2 D L A0 h eta S h0 lStar lam sh) :
    S2 D L A0 h eta S h0 lStar lam (fun τ => tightSh (kCl D) (Uv (lam τ)) (sh τ)) := by sorry
