-- Prove2me | Theorems.hex_6b.hex_67.Thm_P2M_GlobalTheory_EmbSep_cmEmbeddings_integral_and_distinct_mod_maximal__5cdb500795d9
-- name    : P2M_GlobalTheory_EmbSep_cmEmbeddings_integral_and_distinct_mod_maximal__5cdb500795d9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:58.122127+00:00
-- url     : https://prove2.me/theorems/6b67d6b1-6b55-587c-abcc-321d626f5786
-- title:
--   P2 M Global Theory Emb Sep cm Embeddings integral and distinct mod maximal  5cdb500795d9: P2 M Global Theory Emb Sep cm Embeddings integral and distinct mod maximal  5cdb500795d9
-- statement:
--   The P2 M Global Theory Emb Sep cm Embeddings integral and distinct mod maximal  5cdb500795d9 construction uses the P2 M Global Theory Emb Sep cm Embeddings integral and distinct mod maximal  5cdb500795d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmEmbeddingsIntegralAndDistinctModMaximal.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmEmbeddingsIntegralAndDistinctModMaximal.lean#L59-L85

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.EmbSep

theorem P2M_GlobalTheory_EmbSep_cmEmbeddings_integral_and_distinct_mod_maximal__5cdb500795d9 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (lv : Level H) (c : Coeff lv) (T : CDVR) (io : c.F →+* T.Fr) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ¬ (V.l : ℤ) ∣ NumberField.discr E → (∀ τ x, V.Ge 0 (emA3 io ι τ x)) ∧ ∀ τ τ' : E →+* ℂ, τ ≠ τ' → ∃ a : 𝓞 E, V.v (emA3 io ι τ a - emA3 io ι τ' a) = 0 := by sorry

alias «GlobalTheory».«EmbSep».«cmEmbeddings_integral_and_distinct_mod_maximal'» := P2M_GlobalTheory_EmbSep_cmEmbeddings_integral_and_distinct_mod_maximal__5cdb500795d9
