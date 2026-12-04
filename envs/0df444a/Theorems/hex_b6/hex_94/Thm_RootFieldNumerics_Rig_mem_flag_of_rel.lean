-- Prove2me | Theorems.hex_b6.hex_94.Thm_RootFieldNumerics_Rig_mem_flag_of_rel
-- name    : RootFieldNumerics.Rig.mem_flag_of_rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:34.712426+00:00
-- url     : https://prove2.me/theorems/b69491e1-e79f-5e2f-9daa-cb0b0dc36559
-- title:
--   Rig: mem flag of rel
-- statement:
--   The Rig construction uses the mem flag of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MemFlagOfRel.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/MemFlagOfRel.lean#L61-L79

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_99.hex_f8.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemFlagOfRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Rig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.HodgeExt
variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] {Rel : Submodule ℂ (W × V)} {m : ℕ}

theorem RootFieldNumerics.Rig.mem_flag_of_rel (h2 : ∀ s, (0, s) ∈ Rel → s = 0) {x : Fin m → W} {ω : Fin m → V} (h : ∀ i, (x i, ω i) ∈ Rel)
    {k : ℕ} {d : W} {s : V} (hd : (d, s) ∈ Rel) (hm : d ∈ flagStep ℂ x k) : s ∈ flagStep ℂ ω k := by sorry
