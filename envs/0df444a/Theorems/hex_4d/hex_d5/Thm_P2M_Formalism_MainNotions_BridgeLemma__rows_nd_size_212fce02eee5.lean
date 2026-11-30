-- Prove2me | Theorems.hex_4d.hex_d5.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:00:51.809331+00:00
-- url     : https://prove2.me/theorems/4dd5c3ee-07a1-4533-bb51-f7e8c9595c33
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows nd size 212fce02eee5: P2 M Formalism Main Notions Bridge Lemma  rows nd size 212fce02eee5
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows nd size 212fce02eee5 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows nd size 212fce02eee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L278-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L278-L290

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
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
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (𝒵 : Finset (GramM D))
    (h𝒵 : ∀ Z ∈ 𝒵, wordPairGramGood X u u' large₂ c Z) :
    ∑ Z ∈ 𝒵, sizeZ D large₂.sc.b Ch Z ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) ≤ rows_Phi D large₂ c Ch := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_nd_size» := P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5
