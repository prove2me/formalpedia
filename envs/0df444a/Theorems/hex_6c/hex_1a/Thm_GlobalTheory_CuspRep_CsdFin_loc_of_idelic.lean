-- Prove2me | Theorems.hex_6c.hex_1a.Thm_GlobalTheory_CuspRep_CsdFin_loc_of_idelic
-- name    : GlobalTheory.CuspRep.CsdFin.loc_of_idelic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:44.95188+00:00
-- url     : https://prove2.me/theorems/6c1aee69-1fe0-5b4a-9f21-60983b9a0cd4
-- title:
--   Csd Fin: loc of idelic
-- statement:
--   The Csd Fin construction uses the loc of idelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharConjSelfDualFiniteIdelicIffLocal.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharConjSelfDualFiniteIdelicIffLocal.lean#L16-L23

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_4b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualFiniteIdelicIffLocal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense GlobalTheory.CuspRep.NormTriv
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CsdFin
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation "𝐜" => AlgEquiv.toRingEquiv (IsCMField.complexConj L)

theorem GlobalTheory.CuspRep.CsdFin.loc_of_idelic (χ : HChar L)
    (h : ∀ u : (Af L)ˣ, χ.1 (finId L (Units.map (conjFin 𝐜).toMonoidHom u)⁻¹) = χ.1 (finId L u))
    {w w' : HeightOneSpectrum (𝓞 L)} (hc : GlobalTheory.Mem.Chr.ConjPl 𝐜 w w') (k : Lˣ) :
    χ.locK w' (cU 𝐜 k) = (χ.locK w k)⁻¹ := by sorry
