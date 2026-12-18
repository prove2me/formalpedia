-- Prove2me | Theorems.hex_97.hex_46.Thm_GlobalTheory_BaseAtCompan_smul_mem_of_mem_compan
-- name    : GlobalTheory.BaseAtCompan.smul_mem_of_mem_compan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:58:06.419672+00:00
-- url     : https://prove2.me/theorems/9746f89f-a668-5106-bf4b-6adb97c9f3e3
-- title:
--   Base At Compan: smul mem of mem compan
-- statement:
--   The Base At Compan construction uses the smul mem of mem compan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvCoordsIsBasisAtBaseLatticeOfStdCompanion.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvCoordsIsBasisAtBaseLatticeOfStdCompanion.lean#L31-L54

import Mathlib
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvCoordsIsBasisAtBaseLatticeOfStdCompanion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BaseAtCompan

theorem GlobalTheory.BaseAtCompan.smul_mem_of_mem_compan {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    {R : Ranks} (sp : Spaces R F E) {σ : E →ₐ[F] E} (hσ : (σ : E →+* E) = (sp.cm.sig : E →+* E)) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} (S : StepLevel F E σ J T f bad) (a : 𝓞 E)
    (y : Fin n → E) (hy : y ∈ compan (sp := sp) J a S.Lb) : (T : E) • y ∈ S.Lb := by sorry
