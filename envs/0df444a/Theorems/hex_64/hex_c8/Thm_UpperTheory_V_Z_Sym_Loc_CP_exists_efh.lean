-- Prove2me | Theorems.hex_64.hex_c8.Thm_UpperTheory_V_Z_Sym_Loc_CP_exists_efh
-- name    : UpperTheory.V.Z.Sym.Loc.CP.exists_efh
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:02.552244+00:00
-- url     : https://prove2.me/theorems/64c87989-580b-5ace-893a-a31e210dd3de
-- title:
--   CP: exists efh
-- statement:
--   The CP construction uses the exists efh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/ExistsPsi.lean#L134-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/ExistsPsi.lean#L134-L152

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.CP.exists_efh {s : K} {β : Etau K τ} (hD : τ ^ 2 - 4 ≠ 0) (h2 : (2 : K) ≠ 0) (hs : s ≠ 0) (hβ : IsUnit β) {y₁ y₂ : Etau K τ}
    (hg : (y₂ * star y₁).im ≠ 0) : ∃ e f h, psi s β e y₁ = 0 ∧ psi s β e y₂ = y₁ ∧ psi s β f y₁ = y₂ ∧ psi s β f y₂ = 0 ∧
      psi s β h y₁ = -y₁ ∧ psi s β h y₂ = y₂ := by sorry
