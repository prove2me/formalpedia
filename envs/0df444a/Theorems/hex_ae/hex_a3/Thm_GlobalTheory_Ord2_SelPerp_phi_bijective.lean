-- Prove2me | Theorems.hex_ae.hex_a3.Thm_GlobalTheory_Ord2_SelPerp_phi_bijective
-- name    : GlobalTheory.Ord2.SelPerp.phi_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:29:50.295073+00:00
-- url     : https://prove2.me/theorems/aea30073-f7e5-5910-8cbb-5df0bde9d6bd
-- title:
--   Sel Perp: phi bijective
-- statement:
--   The Sel Perp construction uses the phi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualSelmerClassesGiveNoncohomologousCochains.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualSelmerClassesGiveNoncohomologousCochains.lean#L16-L42

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdDualGeneratorPairingModPowNondegenerateStatement
import Definitions.hex_34.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOrdDualGeneratorPairingOfAdditiveMapStatement
import Definitions.hex_18.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDualStatement
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualCocycleCoboundaryOnInertiaOfOrthogonalStatement
import Definitions.hex_43.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualCocycleCoboundaryOnStableLineOfOrthogonalStatement
import Definitions.hex_3b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerClassesGiveNoncohomologousCochains
import Theorems.hex_64.hex_28.Thm_MassDataIdxSplit_phi_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelPerp

theorem GlobalTheory.Ord2.SelPerp.phi_bijective : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (n : ℕ), Function.Bijective (GlobalTheory.Ord2.SelPerp.Phi c n) := by sorry
