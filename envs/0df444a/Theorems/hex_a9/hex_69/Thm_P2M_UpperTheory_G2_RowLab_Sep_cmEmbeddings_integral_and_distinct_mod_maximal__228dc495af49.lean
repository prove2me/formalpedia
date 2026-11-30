-- Prove2me | Theorems.hex_a9.hex_69.Thm_P2M_UpperTheory_G2_RowLab_Sep_cmEmbeddings_integral_and_distinct_mod_maximal__228dc495af49
-- name    : P2M_UpperTheory_G2_RowLab_Sep_cmEmbeddings_integral_and_distinct_mod_maximal__228dc495af49
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:02.935264+00:00
-- url     : https://prove2.me/theorems/a96940e9-52a8-54aa-b172-88cf82ead2fd
-- title:
--   P2 M Upper Theory G2 Row Lab Sep cm Embeddings integral and distinct mod maximal  228dc495af49: P2 M Upper Theory G2 Row Lab Sep cm Embeddings integral and distinct mod maximal  228dc495af49
-- statement:
--   The P2 M Upper Theory G2 Row Lab Sep cm Embeddings integral and distinct mod maximal  228dc495af49 construction uses the P2 M Upper Theory G2 Row Lab Sep cm Embeddings integral and distinct mod maximal  228dc495af49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/RowLab.lean#L322-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/RowLab.lean#L322-L348

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab UpperTheory.G2.RowLab.Sep

theorem P2M_UpperTheory_G2_RowLab_Sep_cmEmbeddings_integral_and_distinct_mod_maximal__228dc495af49 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (lv : Level H) (c : Coeff lv) (T : CDVR) (io : c.F →+* T.Fr) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ¬ (V.l : ℤ) ∣ NumberField.discr E → (∀ τ x, V.Ge 0 (emA3 io ι τ x)) ∧ ∀ τ τ' : E →+* ℂ, τ ≠ τ' → ∃ a : 𝓞 E, V.v (emA3 io ι τ a - emA3 io ι τ' a) = 0 := by sorry

alias «UpperTheory».«G2».«RowLab».«Sep».«cmEmbeddings_integral_and_distinct_mod_maximal'» := P2M_UpperTheory_G2_RowLab_Sep_cmEmbeddings_integral_and_distinct_mod_maximal__228dc495af49
