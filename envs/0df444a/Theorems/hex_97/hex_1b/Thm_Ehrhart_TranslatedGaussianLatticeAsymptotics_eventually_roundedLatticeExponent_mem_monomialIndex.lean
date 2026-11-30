-- Prove2me | Theorems.hex_97.hex_1b.Thm_Ehrhart_TranslatedGaussianLatticeAsymptotics_eventually_roundedLatticeExponent_mem_monomialIndex
-- name    : Ehrhart.TranslatedGaussianLatticeAsymptotics.eventually_roundedLatticeExponent_mem_monomialIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:46.631058+00:00
-- url     : https://prove2.me/theorems/971ba64a-078f-43a8-846a-bed567118580
-- title:
--   Ehrhart.TranslatedGaussianLatticeAsymptotics.eventually_roundedLatticeExponent_mem_monomialIndex
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.TranslatedGaussianLatticeAsymptotics
open Set Filter MeasureTheory Matrix
open scoped Topology BigOperators

theorem Ehrhart.TranslatedGaussianLatticeAsymptotics.eventually_roundedLatticeExponent_mem_monomialIndex
    {n : ℕ} (K : CenteredBody n)
    {u : Space n} (hu : u ∈ interior K.carrier) :
    ∀ᶠ k : ℕ in atTop,
      roundedLatticeExponent k u ∈
        LatticeAsymptotics.monomialIndex K k := by sorry
