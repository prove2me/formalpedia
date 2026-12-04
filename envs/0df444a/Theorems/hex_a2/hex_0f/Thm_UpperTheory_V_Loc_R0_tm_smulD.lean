-- Prove2me | Theorems.hex_a2.hex_0f.Thm_UpperTheory_V_Loc_R0_tm_smulD
-- name    : UpperTheory.V.Loc.R0.tm_smulD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:42:41.000484+00:00
-- url     : https://prove2.me/theorems/a20fdf10-3ed1-5084-bdc8-7ae54b9a8cab
-- title:
--   R0: tm smul D
-- statement:
--   The R0 construction uses the tm smul D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L67-L76

import Definitions.hex_e6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemGKBot
import Definitions.hex_a1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFilDDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {l : ℕ} [Fact l.Prime]
variable {G A V V' : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V]
  [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [AddCommGroup V'] [Module A V'] [Module ℚ_[l] V']
  [IsScalarTower ℚ_[l] A V']
variable (φ : G →* GQ l) {ρ : Representation A G V} {ρ' : Representation A G V'} (f : V →ₗ[A] V')

theorem UpperTheory.V.Loc.R0.tm_smulD (K : FinExt l) (c : A ⊗[ℚ_[l]] ↥K.1) (y : V ⊗[ℚ_[l]] Bdr l) :
    tm l _ f (smulD V K c y) = smulD V' K c (tm l _ f y) := by sorry
