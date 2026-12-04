-- Prove2me | Theorems.hex_85.hex_17.Thm_GlobalTheory_LevelHecke_PairToLevel_loc_map
-- name    : GlobalTheory.LevelHecke.PairToLevel.loc_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:46:37.865274+00:00
-- url     : https://prove2.me/theorems/8517b444-2f8f-544e-af66-44a9e29c1609
-- title:
--   Pair To Level: loc map
-- statement:
--   The Pair To Level construction uses the loc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalUnitaryPairToPairComponentMemLocalLevel.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalUnitaryPairToPairComponentMemLocalLevel.lean#L119-L122

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LevelHecke.PairToLevel.loc_map {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k] (res : R →+* k)
    (g : V ≃ₗ[R] V) (M : Submodule R V) (x : V) :
    x ∈ loc res (M.map (g : V →ₗ[R] V)) ↔ g.symm x ∈ loc res M := by sorry
