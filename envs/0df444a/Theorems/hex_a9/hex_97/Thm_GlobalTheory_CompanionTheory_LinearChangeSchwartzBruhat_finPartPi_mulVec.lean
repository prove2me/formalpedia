-- Prove2me | Theorems.hex_a9.hex_97.Thm_GlobalTheory_CompanionTheory_LinearChangeSchwartzBruhat_finPartPi_mulVec
-- name    : GlobalTheory.CompanionTheory.LinearChangeSchwartzBruhat.finPartPi_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:57:23.480142+00:00
-- url     : https://prove2.me/theorems/a99793f9-c63d-5fdc-bee4-3f143fe69540
-- title:
--   Linear Change Schwartz Bruhat: fin Part Pi mul Vec
-- statement:
--   The Linear Change Schwartz Bruhat construction uses the fin Part Pi mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearChangeMemSchwartzBruhatPi.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearChangeMemSchwartzBruhatPi.lean#L53-L56

import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_9d.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open scoped SchwartzMap Classical
set_option synthInstance.maxSize 1000
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearChangeSchwartzBruhat
open GroundTheory.Automorphic.Adele2 NumberField.mixedEmbedding
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.LinearChangeSchwartzBruhat.finPartPi_mulVec (A : Matrix ι ι 𝔸[k]) (x : ι → 𝔸[k]) :
    finPartPi (A *ᵥ x) = A.map finRingHom *ᵥ finPartPi x := by sorry
