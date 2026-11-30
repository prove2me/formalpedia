-- Prove2me | Theorems.hex_51.hex_b8.Thm_P2M_Formalism_MainNotions_BridgeLemma__prod_term_weight_pow_le_d78a146197bc
-- name    : P2M_Formalism_MainNotions_BridgeLemma__prod_term_weight_pow_le_d78a146197bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:18.473774+00:00
-- url     : https://prove2.me/theorems/51b8ea47-662e-56b8-9086-3a2921669380
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  prod term weight pow le d78a146197bc: P2 M Formalism Main Notions Bridge Lemma  prod term weight pow le d78a146197bc
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  prod term weight pow le d78a146197bc construction uses the P2 M Formalism Main Notions Bridge Lemma  prod term weight pow le d78a146197bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L107-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L107-L129

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_a1.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneN
import Definitions.hex_36.hex_cf.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneA
import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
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

theorem P2M_Formalism_MainNotions_BridgeLemma__prod_term_weight_pow_le_d78a146197bc (hH0 : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (h6 : VanishingOnXAndXPlus.adm6 D large₂ C' Cl Cg cb Cu cT CT C0 δ)
    (hδ2 : δ ≤ 1 / 2) : ∏ τ, tvPr D τ u' ^ D.R.k ≤ 2 * C0 * GamS D large₂ ^ 2 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«prod_term_weight_pow_le» := P2M_Formalism_MainNotions_BridgeLemma__prod_term_weight_pow_le_d78a146197bc
