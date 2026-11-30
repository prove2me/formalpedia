-- Prove2me | Theorems.hex_5c.hex_ea.Thm_P2M_Formalism_MainNotions_BridgeLemma__weightRatio_le_4983c3fb3000
-- name    : P2M_Formalism_MainNotions_BridgeLemma__weightRatio_le_4983c3fb3000
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:34.371876+00:00
-- url     : https://prove2.me/theorems/5ceafdc0-e12d-5329-86d8-3c6c63023a0a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  weight Ratio le 4983c3fb3000: P2 M Formalism Main Notions Bridge Lemma  weight Ratio le 4983c3fb3000
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  weight Ratio le 4983c3fb3000 construction uses the P2 M Formalism Main Notions Bridge Lemma  weight Ratio le 4983c3fb3000 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneE.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneE.lean#L96-L106

import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm C : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__weightRatio_le_4983c3fb3000 (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) (h1 : 4 * Real.sqrt A ≤ C) :
    wordPairWeightRatio D u u' ≤ C * (gg D)⁻¹ ^ (2 * D.R.rS + 1) * ((D.R.k : ℝ) ^ D.R.rS)⁻¹ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«weightRatio_le» := P2M_Formalism_MainNotions_BridgeLemma__weightRatio_le_4983c3fb3000
