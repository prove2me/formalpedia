-- Prove2me | Theorems.hex_c0.hex_20.Thm_GlobalTheory_Mum_PolTens_tv_add
-- name    : GlobalTheory.Mum.PolTens.tv_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:49:24.799286+00:00
-- url     : https://prove2.me/theorems/c0207259-709f-5391-bb79-bed179dcaa6d
-- title:
--   Pol Tens: tv add
-- statement:
--   The Pol Tens construction uses the tv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTrivialMumfordFormalSumLatticeAdditivityRelati.lean#L209-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTrivialMumfordFormalSumLatticeAdditivityRelati.lean#L209-L210

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialCubicalThetaFinsuppTensor
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBase
import Definitions.hex_7a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTrivialMumfordFormalSumLatticeAdditivityRelati
import Theorems.hex_eb.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tv_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {Q : Data R} {D' : DegPre R} {pr : Fin r → (D'.P.A ⟶ Q.B)}
variable (Q) {X' : Type} [AddCommGroup X'] (xe : X' ≃+ (Fin r → Q.X))

theorem GlobalTheory.Mum.PolTens.tv_add (n n' : PVec r →₀ ℤ) (z J) (y y' : X') : tv Q xe (n + n') z J y y' = tv Q xe n z J y y' * tv Q xe n' z J y y' := by sorry
