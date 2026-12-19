-- Prove2me | Theorems.hex_70.hex_65.Thm_UpperTheory_V_Ws_Pt_trCont
-- name    : UpperTheory.V.Ws.Pt.trCont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:29:21.602152+00:00
-- url     : https://prove2.me/theorems/7065f1bf-f20c-5a36-8083-eec3dad111a7
-- title:
--   Pt: tr Cont
-- statement:
--   The Pt construction uses the tr Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeCont.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeCont.lean#L24-L47

import Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeMemDec
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_dc.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeCont
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pt

theorem UpperTheory.V.Ws.Pt.trCont {Γ k ι : Type} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] [CommRing k] [TopologicalSpace k]
    [IsTopologicalRing k] [Fintype ι] [DecidableEq ι] (r : Γ →* Matrix ι ι k) (hr : Irr r)
    (ht : Continuous fun g => (r g).trace) : Continuous r := by sorry
