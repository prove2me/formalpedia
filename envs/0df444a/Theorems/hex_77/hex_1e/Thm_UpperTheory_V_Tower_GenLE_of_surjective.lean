-- Prove2me | Theorems.hex_77.hex_1e.Thm_UpperTheory_V_Tower_GenLE_of_surjective
-- name    : UpperTheory.V.Tower.GenLE.of_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:26:02.232123+00:00
-- url     : https://prove2.me/theorems/771ece81-6485-5929-ad70-f8c922ff4e9c
-- title:
--   Gen LE: of surjective
-- statement:
--   The Gen LE construction uses the of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/XTwApplyApply.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/XTwApplyApply.lean#L19-L22

import Definitions.hex_1a.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FunRepMem
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.Tower

theorem UpperTheory.V.Tower.GenLE.of_surjective {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {n : ℕ} (h : GenLE R M n) (f : M →ₗ[R] M') (hf : Function.Surjective f) : GenLE R M' n := by sorry
