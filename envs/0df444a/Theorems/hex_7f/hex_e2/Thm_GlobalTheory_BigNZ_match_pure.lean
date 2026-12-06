-- Prove2me | Theorems.hex_7f.hex_e2.Thm_GlobalTheory_BigNZ_match_pure
-- name    : GlobalTheory.BigNZ.match_pure
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:04:17.684951+00:00
-- url     : https://prove2.me/theorems/7fe2c7ba-88d3-527f-8d13-90162d929b4e
-- title:
--   Big NZ: match pure
-- statement:
--   The Big NZ construction uses the match pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L84-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L84-L98

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.BigNZ.match_pure (hT : IsTriple B G X om om') {f f' φ φ'} (hf : f ∈ G.M.Pol B.ψ B.emb) (hf' : f' ∈ G.M'.Pol B.ψ B.emb)
    (h : Fam G.M φ) (h' : Fam G.M' φ') (h1 : φ' B.v₁ ∈ G.M'.SoLoc B.ψ B.τ₁) (e : R.p f = R.p' f')
    (e' : ∀ v, Rf.p v (φ v) = Rf.p' v (φ' v)) :
    Match B G X R Rf (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f' φ') := by sorry
