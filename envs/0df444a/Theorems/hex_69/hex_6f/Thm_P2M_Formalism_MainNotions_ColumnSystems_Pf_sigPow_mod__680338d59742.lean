-- Prove2me | Theorems.hex_69.hex_6f.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_sigPow_mod__680338d59742
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_sigPow_mod__680338d59742
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:06:08.553915+00:00
-- url     : https://prove2.me/theorems/696f4917-b69b-5cdf-ab7f-bd4ebcd90515
-- title:
--   P2 M Formalism Main Notions Column Systems Pf sig Pow mod  680338d59742: P2 M Formalism Main Notions Column Systems Pf sig Pow mod  680338d59742
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf sig Pow mod  680338d59742 construction uses the P2 M Formalism Main Notions Column Systems Pf sig Pow mod  680338d59742 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L52-L54

import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_sigPow_mod__680338d59742 (p f : ℕ) [Fact p.Prime] (s : ℤ) : sigPow p f s = sigPow p f (s % (f : ℤ)) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«sigPow_mod'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_sigPow_mod__680338d59742
