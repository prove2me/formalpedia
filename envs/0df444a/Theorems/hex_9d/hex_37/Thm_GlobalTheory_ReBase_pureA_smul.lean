-- Prove2me | Theorems.hex_9d.hex_37.Thm_GlobalTheory_ReBase_pureA_smul
-- name    : GlobalTheory.ReBase.pureA_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:53.045049+00:00
-- url     : https://prove2.me/theorems/9d37ed9e-da4a-53cb-95be-302ee3c21c9d
-- title:
--   Re Base: pure A smul
-- statement:
--   The Re Base construction uses the pure A smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseMain.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseMain.lean#L110-L113

import Mathlib
import Definitions.hex_fc.hex_b4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseUniq
import Definitions.hex_32.hex_d1.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseReal
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Definitions.hex_c3.hex_39.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseZeta
import Definitions.hex_99.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataRestrictionUnique
import Definitions.hex_24.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalIsomorphismScalars
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_1e.hex_eb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseMain
import Theorems.hex_5b.hex_e4.Thm_GlobalTheory_WeilAdm_pureA_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {V : Spc F E a} {V' : Spc F E a'} {Z : Spc F E (a + a')}
variable {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ReBase.pureA_smul {κ : Type} [Fintype κ] (c : ℂ) (f : SInf F κ) (g : (κ → Af F) → ℂ) :
    pureA F (⇑(c • f)) g = c • pureA F f g := by sorry
