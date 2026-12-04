-- Prove2me | Theorems.hex_5e.hex_bc.Thm_P2M_GlobalTheory_PsCo_Pc_IsPC__isPCG_eb2eb2d1e9d3
-- name    : P2M_GlobalTheory_PsCo_Pc_IsPC__isPCG_eb2eb2d1e9d3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:09:44.828045+00:00
-- url     : https://prove2.me/theorems/5ebc3286-84c9-5032-b8ea-9f1f54bbc1d7
-- title:
--   P2 M Global Theory Ps Co Pc Is PC  is PCG eb2eb2d1e9d3: P2 M Global Theory Ps Co Pc Is PC  is PCG eb2eb2d1e9d3
-- statement:
--   The P2 M Global Theory Ps Co Pc Is PC  is PCG eb2eb2d1e9d3 construction uses the P2 M Global Theory Ps Co Pc Is PC  is PCG eb2eb2d1e9d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TestFnConstTermVanishX.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TestFnConstTermVanishX.lean#L36-L40

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Orb
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc
open Formalism.REAL (UJ KG)
open Formalism.MainNotions.S (IsDS)

theorem P2M_GlobalTheory_PsCo_Pc_IsPC__isPCG_eb2eb2d1e9d3 {r : ℕ} {ε : Fin r → Bool} {lam : Fin r → ℤ} {μ : Measure (UJ ε)} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] {D : Matrix (Fin r) (Fin r) ℂ → (X →L[ℂ] X)} {hD : IsDS ε (fun a => (lam a : ℝ)) D}
    {f : UJ ε → ℂ} (h : IsPC' ε lam μ D hD f) : haveI := hD.1; IsPCG (ujMat ε) μ (ujRep hD.2.2.1) f := by sorry

alias «GlobalTheory».«PsCo».«Pc».«IsPC'».«isPCG» := P2M_GlobalTheory_PsCo_Pc_IsPC__isPCG_eb2eb2d1e9d3
