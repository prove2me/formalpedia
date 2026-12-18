-- Prove2me | Theorems.hex_98.hex_8e.Thm_GlobalTheory_LevStab_globLat_compan_of_lev
-- name    : GlobalTheory.LevStab.globLat_compan_of_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:15.996699+00:00
-- url     : https://prove2.me/theorems/988e7b28-f99b-533f-9dfc-0091d85e3eb1
-- title:
--   Lev Stab: glob Lat compan of lev
-- statement:
--   The Lev Stab construction uses the glob Lat compan of lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L155-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L155-L172

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlobLatCompanOfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevStab

theorem GlobalTheory.LevStab.globLat_compan_of_lev {D : D7} (i : ℕ) (hi : i ≤ D.R.m) {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
    (lev : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad) (a : 𝓞 D.host.E) (g) (hg : g ∈ lev.U) :
    Formalism.UG.CS.globLat g (compan (sp := D.sp) (gramN D i hi) a lev.Lb) = compan (sp := D.sp) (gramN D i hi) a lev.Lb := by sorry
