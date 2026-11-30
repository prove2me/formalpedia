-- Prove2me | Theorems.hex_4e.hex_81.Thm_LateralTheory_EtaleFoundations_KMC_D_change
-- name    : LateralTheory.EtaleFoundations.KMC.D_change
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:15.454737+00:00
-- url     : https://prove2.me/theorems/4e811086-bd62-5776-834c-59989a2b16ac
-- title:
--   KMC: D change
-- statement:
--   The KMC construction uses the D change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumMulCocPf.lean#L74-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumMulCocPf.lean#L74-L99

import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Definitions.hex_b7.hex_62.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_8f.hex_1c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainExistsOfNaturalEvaluation
import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_b8.hex_ef.Def_Development_EtaleCohomology_TateTwists_KumMulCocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.KMC
variable (q : ℕ)

theorem LateralTheory.EtaleFoundations.KMC.D_change (hk : IsKum q (kumT q)) (hp : EtalePrimitiveRootsExistLocally) (hs : EtaleSheafSectionsSeparatedAndGlue) [NeZero q]
    {V : Scheme.{0}} (hq : IsUnit (q : Γ(V, ⊤))) (a a' b : (Γ(V, ⊤))ˣ) (h : a' ^ q = a ^ q) :
    D q V a' b = D q V a b := by sorry
