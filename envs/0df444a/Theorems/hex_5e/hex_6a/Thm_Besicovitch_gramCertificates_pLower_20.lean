-- Prove2me | Theorems.hex_5e.hex_6a.Thm_Besicovitch_gramCertificates_pLower_20
-- name    : Besicovitch.gramCertificates_pLower_20
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:48.137812+00:00
-- url     : https://prove2.me/theorems/5e6ac5d9-7e15-5476-8e9b-265a06eabb29
-- title:
--   Besicovitch: gram Certificates p Lower 20
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L544-L545
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L544-L545

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_20 :
    (gramCertificates 20).pLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_20
