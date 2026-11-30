-- Prove2me | Theorems.hex_57.hex_e1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_5934b034baac
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_5934b034baac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:21.233508+00:00
-- url     : https://prove2.me/theorems/57e1bf8b-f8e3-5020-8510-769074bae2f9
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows mean real 5934b034baac: P2 M Formalism Main Notions Bridge Lemma  rows mean real 5934b034baac
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows mean real 5934b034baac construction uses the P2 M Formalism Main Notions Bridge Lemma  rows mean real 5934b034baac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L133-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L133-L153

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_5934b034baac {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (what₂ : Finset (LatV D)) (N : LatV D → ℕ∞) (B : ℝ)
    (hB : 0 ≤ B) (hM : MeanLe D F0 what₂ N B) (n : LatV D → ℕ) (hn : ∀ Λ ∈ what₂, (n Λ : ℕ∞) ≤ N Λ) :
    ∑ Λ ∈ what₂, wRow D F0 Λ * n Λ ≤ massRows D F0 what₂ * B := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_mean_real» := P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_5934b034baac
