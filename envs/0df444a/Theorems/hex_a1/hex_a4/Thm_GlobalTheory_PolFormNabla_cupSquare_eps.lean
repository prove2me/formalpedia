-- Prove2me | Theorems.hex_a1.hex_a4.Thm_GlobalTheory_PolFormNabla_cupSquare_eps
-- name    : GlobalTheory.PolFormNabla.cupSquare_eps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:15:16.482485+00:00
-- url     : https://prove2.me/theorems/a1a454a8-8f0e-52eb-b12f-3517cffba1e3
-- title:
--   Pol Form Nabla: cup Square eps
-- statement:
--   The Pol Form Nabla construction uses the cup Square eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPolFormIsNabla.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPolFormIsNabla.lean#L21-L28

import Mathlib
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntLatGEqCanLatOfSurjective
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Definitions.hex_06.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompOfIsFilLift
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystal
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_72.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPolFormIsNabla
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS GlobalTheory.LogDR GlobalTheory.CanExtM
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolFormNabla

theorem GlobalTheory.PolFormNabla.cupSquare_eps {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) : GlobalTheory.AbDual.CupSquare (epsDP R) (GlobalTheory.DeRham.epsRed R) A := by sorry
