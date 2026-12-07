-- Prove2me | Theorems.hex_cb.hex_e0.Thm_GlobalTheory_TrueGeo_AlgPtHom_exists_evalHom
-- name    : GlobalTheory.TrueGeo.AlgPtHom.exists_evalHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:06.441176+00:00
-- url     : https://prove2.me/theorems/cbe0c25d-7c87-577b-91fd-8812027cd68a
-- title:
--   Alg Pt Hom: exists eval Hom
-- statement:
--   The Alg Pt Hom construction uses the exists eval Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GermTopStalkClosedPointTo.lean#L20-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GermTopStalkClosedPointTo.lean#L20-L54

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_0e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermTopStalkClosedPointTo
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.AlgPtHom

theorem GlobalTheory.TrueGeo.AlgPtHom.exists_evalHom : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Y.X.Opens) (y : AlgPt Y) (hx : below y.1 ∈ V),
    ∃ φ : Γ(Y.X, V) →+* AlgebraicClosure F,
      (∀ a, valAt y.1 (fnOf V (gen_mem hx) a) = φ a) ∧
      (∀ b, below y.1 ∉ Y.X.basicOpen b → φ b = 0) ∧
      ∀ c : F, φ ((Y.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (algebraMap F Γ(Y.X, ⊤) c)) =
        algebraMap F (AlgebraicClosure F) c := by sorry
