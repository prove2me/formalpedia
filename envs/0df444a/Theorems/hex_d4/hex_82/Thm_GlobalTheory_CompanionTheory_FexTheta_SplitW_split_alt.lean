-- Prove2me | Theorems.hex_d4.hex_82.Thm_GlobalTheory_CompanionTheory_FexTheta_SplitW_split_alt
-- name    : GlobalTheory.CompanionTheory.FexTheta.SplitW.split_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:42.213486+00:00
-- url     : https://prove2.me/theorems/d48284e8-25aa-5bc3-96a2-508df94e3fe1
-- title:
--   Split W: split alt
-- statement:
--   The Split W construction uses the split alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerDiagonalNorm.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerDiagonalNorm.lean#L61-L89

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_29.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonalStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_4e.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerDiagonalNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.SplitW

theorem GlobalTheory.CompanionTheory.FexTheta.SplitW.split_alt : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
    L.ok → L.IsSp → ∀ (g : GL (Fin 2) (Qv v)) (κ : Kˣ),
      L.W (dg2 (nv v κ) 1 * g) = cW L κ * mp (nv v κ) (1 / 2) * locI L g κ := by sorry
