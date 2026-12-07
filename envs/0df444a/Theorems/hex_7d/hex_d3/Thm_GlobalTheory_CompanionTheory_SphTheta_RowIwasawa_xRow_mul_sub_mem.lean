-- Prove2me | Theorems.hex_7d.hex_d3.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_xRow_mul_sub_mem
-- name    : GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.xRow_mul_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:06.77697+00:00
-- url     : https://prove2.me/theorems/7dd324cf-c50b-50e7-bec7-72e161e12f0d
-- title:
--   Row Iwasawa: x Row mul sub mem
-- statement:
--   The Row Iwasawa construction uses the x Row mul sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEntryLeMRow.lean#L120-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEntryLeMRow.lean#L120-L141

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.RowIwasawa
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.xRow_mul_sub_mem (g k : GL (Fin 2) F) (hk : k ∈ GLnLocal.integralGL F 2)
    (hD : modulus (g.val).det ≤ modulus (mRow g) ^ 2) : xRow (g * k) - xRow g ∈ 𝒪[F] := by sorry
