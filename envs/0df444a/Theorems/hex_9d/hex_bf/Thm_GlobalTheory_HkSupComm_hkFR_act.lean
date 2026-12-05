-- Prove2me | Theorems.hex_9d.hex_bf.Thm_GlobalTheory_HkSupComm_hkFR_act
-- name    : GlobalTheory.HkSupComm.hkFR_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:07:39.803487+00:00
-- url     : https://prove2.me/theorems/9dbf8f16-7908-5531-acb0-ac3ca7b5aebf
-- title:
--   Hk Sup Comm: hk FR act
-- statement:
--   The Hk Sup Comm construction uses the hk FR act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeckeEltAll.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHeckeEltAll.lean#L162-L177

import Mathlib
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeSupportLattices
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupLatticeLocalisationOfUnitBall
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceOfValuationRing
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ZeroDegreeOfPinFor
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsIsHeckeSetting
import Definitions.hex_da.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeEltAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HkSupComm
variable {D : D7} (S : RatDat D.ntw)

theorem GlobalTheory.HkSupComm.hkFR_act (i : D.ntw.Tw) (j : ℕ) (b : Bool) (hL : ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j))
    (hs : HeckeStabR S j hL) (k : ℕ) (P : PlE D.host) (hst : RhoStab S j) (hχ : ChiInLL0 S j)
    (hc : ∀ g x, hL k P ((S.A j).ρ g x) = (S.A j).ρ g (hL k P x)) (g : G0g D.nd) (z : Fm S i j b) :
    hkFR S i j b hL hs k P (actG S i j b hst hχ g z) = actG S i j b hst hχ g (hkFR S i j b hL hs k P z) := by sorry
