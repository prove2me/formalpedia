-- Prove2me | Theorems.hex_7b.hex_26.Thm_Formalism_IndefR_Links_RealDat3_reduced_weak_characterisation_comap
-- name    : Formalism.IndefR.Links.RealDat3.reduced_weak_characterisation_comap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:14:54.14147+00:00
-- url     : https://prove2.me/theorems/7b266a5a-03b8-5fea-afef-43302d7795e7
-- title:
--   Real Dat3: reduced weak characterisation comap
-- statement:
--   The Real Dat3 construction uses the reduced weak characterisation comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksComap.lean#L241-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksComap.lean#L241-L270

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_18.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksComap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T T' : Type} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000

theorem Formalism.IndefR.Links.RealDat3.reduced_weak_characterisation_comap {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T' D.R.m} {R : RealDat3 D A3 Ks} {F : Face3 D A3}
    (h : R.ReducedWeakCharacterisation F) {f : T → T'} (hf : Function.Injective f) {t0 : T} (h0 : f t0 = A3.A.μ0) (hex : R.toRealDat.ExLift f)
    (mu : HeightOneSpectrum (𝓞 D.what₂.LL) → T)
    (lam : Fin D.R.m → T → (A3.comap f t0).A.fam.base.Ix → InfinitePlace D.what₂.LL → ℝ) (phs : Fin D.R.m → ℂ)
    (lam3 : Fin D.R.m → T → (A3.comap f t0).fam3.base3.Ix → InfinitePlace D.what₂.LL → ℝ) :
    (R.comap f t0 mu R.twPl R.FW R.kap lam R.err0 phs lam3).ReducedWeakCharacterisation (F.comapLv f t0) := by sorry
