-- Prove2me | Theorems.hex_d0.hex_a4.Thm_Besicovitch_gramCertificates_pUpper_15
-- name    : Besicovitch.gramCertificates_pUpper_15
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:01.944947+00:00
-- url     : https://prove2.me/theorems/d0a423e4-a699-5201-90ee-d64d098ff7ab
-- title:
--   Besicovitch: gram Certificates p Upper 15
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L487-L488
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L487-L488

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_15 :
    (gramCertificates 15).pUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_15
