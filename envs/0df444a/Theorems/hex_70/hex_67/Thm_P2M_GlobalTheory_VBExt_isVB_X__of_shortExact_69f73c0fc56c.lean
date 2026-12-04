-- Prove2me | Theorems.hex_70.hex_67.Thm_P2M_GlobalTheory_VBExt_isVB_X__of_shortExact_69f73c0fc56c
-- name    : P2M_GlobalTheory_VBExt_isVB_X__of_shortExact_69f73c0fc56c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:56:42.502164+00:00
-- url     : https://prove2.me/theorems/70673317-dd65-50bd-9286-9c85f5607ce6
-- title:
--   P2 M Global Theory VBExt is VB X  of short Exact 69f73c0fc56c: P2 M Global Theory VBExt is VB X  of short Exact 69f73c0fc56c
-- statement:
--   The P2 M Global Theory VBExt is VB X  of short Exact 69f73c0fc56c construction uses the P2 M Global Theory VBExt is VB X  of short Exact 69f73c0fc56c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesRankAdd.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesRankAdd.lean#L44-L66

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory GlobalTheory.VBExt

theorem P2M_GlobalTheory_VBExt_isVB_X__of_shortExact_69f73c0fc56c : ∀ (X : Scheme.{0}) (S : ShortComplex X.Modules) (r s : ℕ),
    S.ShortExact → IsVB S.X₁ r → IsVB S.X₃ s → IsVB S.X₂ (r + s) := by sorry

alias «GlobalTheory».«VBExt».«isVB_X₂_of_shortExact» := P2M_GlobalTheory_VBExt_isVB_X__of_shortExact_69f73c0fc56c
