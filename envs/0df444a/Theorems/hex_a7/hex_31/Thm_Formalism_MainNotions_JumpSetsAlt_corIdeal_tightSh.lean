-- Prove2me | Theorems.hex_a7.hex_31.Thm_Formalism_MainNotions_JumpSetsAlt_corIdeal_tightSh
-- name    : Formalism.MainNotions.JumpSetsAlt.corIdeal_tightSh
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:06:52.314225+00:00
-- url     : https://prove2.me/theorems/a731e195-06ce-439f-a915-df52e84d4a72
-- title:
--   Jump Sets Alt: cor Ideal tight Sh
-- statement:
--   The Jump Sets Alt construction uses the cor Ideal tight Sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L722-L725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L722-L725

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

theorem Formalism.MainNotions.JumpSetsAlt.corIdeal_tightSh (L : SizeData₂ D) (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (c : X.Lev l) (mt : Ideal (X.Hk l c))
    (kc : ℕ) (U : D.what₂.Tau → Fin D.R.nV → ℤ) (sh : D.what₂.Tau → ShapeData) :
    CorIdeal L X l h c mt (fun τ => tightSh kc (U τ) (sh τ)) ↔ CorIdeal L X l h c mt sh := by sorry
