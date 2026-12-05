-- Prove2me | Theorems.hex_51.hex_67.Thm_GlobalTheory_Mem_HD_RamBoth_ram_both
-- name    : GlobalTheory.Mem.HD.RamBoth.ram_both
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:50:14.988591+00:00
-- url     : https://prove2.me/theorems/51677c3d-734f-5b21-814a-9d01761f851a
-- title:
--   Ram Both: ram both
-- statement:
--   The Ram Both construction uses the ram both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleCharRamifiedAtAllPrimesOverPlace.lean#L126-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleCharRamifiedAtAllPrimesOverPlace.lean#L126-L135

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleCharRamifiedAtAllPrimesOverPlace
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD GlobalTheory.Mem.HD.RamBoth

theorem GlobalTheory.Mem.HD.RamBoth.ram_both : ∀ (D : D7) (C : CharFrame D) (nch : NChoice D) (Tp : TupTied D C nch), TupPins Tp →
    ∀ (μ : D.what₂.Tup) (v : HeightOneSpectrum (𝓞 D.host.F)) (w P : HeightOneSpectrum (𝓞 D.host.E)),
    w ∈ aboveF (L := D.host.E) D.host.F v → P ∈ aboveF (L := D.host.E) D.host.F v →
    ¬ (Tp.xi μ).UnrAt w → ¬ (Tp.xi μ).UnrAt P := by sorry
