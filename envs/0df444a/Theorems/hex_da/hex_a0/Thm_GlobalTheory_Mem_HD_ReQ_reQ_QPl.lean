-- Prove2me | Theorems.hex_da.hex_a0.Thm_GlobalTheory_Mem_HD_ReQ_reQ_QPl
-- name    : GlobalTheory.Mem.HD.ReQ.reQ_QPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:08:02.552197+00:00
-- url     : https://prove2.me/theorems/daa0ad24-f4e3-5bf0-b337-11fa85a67704
-- title:
--   Re Q: re Q QPl
-- statement:
--   The Re Q construction uses the re Q QPl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedRationalPrimesOfTupleBaseTupleEqEmpty.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedRationalPrimesOfTupleBaseTupleEqEmpty.lean#L305-L306

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOneStatement
import Definitions.hex_e3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SingleBlockDoublingIntegralValueStatement
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleCharRamifiedAtAllPrimesOverPlaceStatement
import Definitions.hex_50.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedRationalPrimesOfTupleBaseTupleEqEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD GlobalTheory.Mem.HD.ReQ
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
variable (Tp : TupTied D C nch) (hp : TupPins Tp) (Pv : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E))
  (hPv : ∀ v, Pv v ∈ aboveF (L := D.host.E) D.host.F v)

theorem GlobalTheory.Mem.HD.ReQ.reQ_QPl (Z₀ : DivX D) (μ : D.what₂.Tup) :
    (reQ Tp hp Pv hPv Z₀).QPl μ = {v : HeightOneSpectrum (𝓞 D.host.F) // Tp.InQ' μ v} := by sorry

attribute [defeq] GlobalTheory.Mem.HD.ReQ.reQ_QPl
