-- Prove2me | Theorems.hex_9b.hex_0b.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_modulus_sub_xRow_le
-- name    : GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.modulus_sub_xRow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:58.05161+00:00
-- url     : https://prove2.me/theorems/9b0bfe96-04dc-5902-8690-c1efb98230da
-- title:
--   Row Iwasawa: modulus sub x Row le
-- statement:
--   The Row Iwasawa construction uses the modulus sub x Row le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEntryLeMRow.lean#L80-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEntryLeMRow.lean#L80-L118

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

theorem GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.modulus_sub_xRow_le (g : GL (Fin 2) F)
    (hD : modulus (g.val).det ≤ modulus (mRow g) ^ 2) (j : Fin 2) :
    modulus (g.val 0 j - xRow g * g.val 1 j) ≤ modulus (mRow g) := by sorry
